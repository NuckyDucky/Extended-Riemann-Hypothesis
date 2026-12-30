"""Separator-adversary game.  Usage: python -B run_game.py W START MODE SEED [RCAP]
START: empty | blind (even w: the [a=c] and [b=d] products)
MODE : greedy   -> adversary key (kills, breaks, closeness)           [task spec: break most witnesses]
       complete -> adversary key (kills, same-decomposition count, breaks, closeness)
Writes game_w{W}_{START}_{MODE}_s{SEED}.json after every round.  Computation, not proof."""
import sys, json, time
from pathlib import Path
import numpy as np
import adv_lib as A

HERE = Path(__file__).parent
C = A.C


def jsonable(o):
    if isinstance(o, np.ndarray):
        return o.tolist()
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, (np.floating,)):
        return float(o)
    if isinstance(o, (np.bool_,)):
        return bool(o)
    raise TypeError(type(o))


def wsummary(wt):
    return dict(family=wt['family'], side=wt['side'], height=wt['height'], hF=wt['hF'], hH=wt['hH'],
                F=wt['F'].tolist(), H=wt['H'].tolist(), verify=wt['verify'])


def budget_for(w, final=False):
    b = dict(max_each=4000, keep_per_family=40, exact_per_family=3, exact_total=24, kernel=True,
             pencil=True, pencil_pairs=60 if w <= 3 else 30, joint=True, am_restarts=6 if w <= 3 else 4, am_iters=30)
    if final:
        b.update(am_restarts=16 if w <= 3 else 8, am_always=True, pencil_pairs=400 if w <= 3 else 80)
        if w == 2:
            b['unit_exhaustive'] = True
            b['chunk'] = 20000
    return b


def main(w, start, mode, seed, rcap=None):
    rng = np.random.default_rng(1000 * w + seed + (0 if mode == 'greedy' else 500) + (0 if start == 'empty' else 50))
    N = 1 << w
    rcap = rcap or (N * N if w <= 2 else (2 ** w + 8 if w == 3 else 2 ** w + 4))
    lst = A.transpose_products(w) if start == 'blind' else []
    extra = A.transpose_products(w) if w % 2 == 0 else []
    n_g = {2: 40, 3: 30, 4: 14, 5: 6}[w]
    pool = A.candidate_pool(w, rng, n_gauges=n_g, n_random={2: 60, 3: 60, 4: 30, 5: 10}[w], extra=extra)
    have = {t.get('hash') or A.thash(C.full_tensor(t)) for t in lst}
    pool = [t for t in pool if t['hash'] not in have]
    Fls = np.stack([A.flat(C.full_tensor(t)).astype(float) for t in pool])
    alive = np.ones(len(pool), bool)
    out = dict(w=w, N=N, start=start, mode=mode, seed=seed, rcap=rcap, pool_size=len(pool),
               pool_sources=dict(gauged_decompositions=n_g, random=int(sum(t['src'] == 'random' for t in pool))),
               rounds=[], scales={'2^(w/2)': 2 ** (w / 2), '2^w': 2 ** w, 'N^2': N * N})
    fn = HERE / ('game_w%d_%s_%s_s%d.json' % (w, start, mode, seed))
    t_start = time.time()
    while True:
        r = len(lst)
        sep = A.Separator(lst, w, rng)
        at_cap = r >= rcap
        rep = A.run_separator(sep, rng, budget_for(w))
        final_rep = None
        if not rep['found']:
            final_rep = A.run_separator(sep, rng, budget_for(w, final=True))
            rep_use = final_rep
        else:
            rep_use = rep
        rd = dict(r=r, list_src=[t.get('src') for t in lst], list_shapes=[(t['u'], t['v']) for t in lst],
                  found=rep_use['found'], best_height=rep_use['best_height'],
                  heights=sorted({x['height'] for x in rep_use['witnesses']}),
                  best=wsummary(rep_use['witnesses'][0]) if rep_use['witnesses'] else None,
                  probes_tried=rep_use['probes_tried'], escapes_numerical=rep_use['escapes_numerical'],
                  exact_checked=rep_use['exact_checked'], exact_escapes=rep_use['exact_escapes'],
                  families={k: v['escapes_numerical'] for k, v in rep_use['families'].items()},
                  am=None if rep_use['am'] is None else {k: v for k, v in rep_use['am'].items()},
                  seconds=rep_use['seconds'], final_budget=final_rep is not None)
        if final_rep is not None and not final_rep['found']:
            rd['blocking'] = 'rational (iota in span_Q M_j(P) for every probe tried, both sides; '\
                             'numerical screen, exact re-check below)'
            # exact re-check of blocking on a sample of the probes tried
            fams = A.fam_structured(N, rng, max_each=600)
            nchk, nesc = 0, 0
            for side in ('F', 'H'):
                for name, P in fams.items():
                    for p in P[:60]:
                        nchk += 1
                        nesc += A.exact_escape(sep.K_exact(p, side), sep.iota)
            rd['exact_recheck'] = dict(checked=nchk, exact_escapes=nesc)
        print('w=%d %s %s r=%d found=%s h=%s esc=%d fam=%s %.1fs' % (
            w, start, mode, r, rd['found'], rd['best_height'], rd['escapes_numerical'],
            rd['best']['family'] if rd['best'] else None, rd['seconds']), flush=True)
        if not rep_use['found'] or at_cap or not alive.any():
            rd['stop'] = 'separator_failed' if not rep_use['found'] else ('rcap' if at_cap else 'pool_empty')
            out['rounds'].append(rd)
            break
        # adversary move
        wits = rep_use['witnesses']
        sc = A.score_candidates(sep, Fls, wits, rep_use['_escapes'], rng)
        must = sc['breaks'][:, 0] & alive
        if mode == 'complete':      # adversary restricted to subproducts of exact decompositions (and blind products)
            must &= np.array([not t['src'].startswith('random') for t in pool])
        if not must.any():
            rd['stop'] = 'no_candidate_breaks_best_witness'
            out['rounds'].append(rd)
            break
        srcs = [t.get('src') for t in lst]
        same = np.array([srcs.count(t['src']) if t['src'].startswith('g') else 0 for t in pool])
        nb = sc['breaks'].sum(1)
        if mode == 'greedy':
            keys = np.lexsort((sc['close'], nb, sc['kills']))
        else:
            keys = np.lexsort((sc['close'], nb, same, sc['kills']))
        keys = [k for k in keys[::-1] if must[k]]
        k = keys[0]
        t = pool[k]
        alive[k] = False
        lst.append(t)
        rd['added'] = dict(src=t['src'], u=t['u'], v=t['v'], kills=int(sc['kills'][k]), breaks=int(nb[k]),
                           of_witnesses=len(wits), close=float(sc['close'][k]), same_dec=int(same[k]),
                           escapes_scored=sc['n_escapes_scored'], max_kills_any=int(sc['kills'].max()))
        out['rounds'].append(rd)
        out['seconds'] = round(time.time() - t_start, 1)
        fn.write_text(json.dumps(out, indent=1, default=jsonable))
    last = out['rounds'][-1]
    if last['stop'] == 'separator_failed':
        # prune: drop terms one at a time (latest first) while the separator still fails
        keep = list(lst)
        log = []
        for t in list(reversed(lst)):
            trial = [x for x in keep if x is not t]
            sp = A.Separator(trial, w, rng)
            rp = A.run_separator(sp, rng, budget_for(w))
            log.append(dict(removed_src=t.get('src'), still_blocked=not rp['found'],
                            witness_height=rp['best_height']))
            if not rp['found']:
                keep = trial
        sp = A.Separator(keep, w, rng)
        rp = A.run_separator(sp, rng, budget_for(w, final=True))
        hs = [x['height'] for x in rp['witnesses']]
        # is Y in the rational span of the pruned list?  (exact rank of the N^4 x r matrix)
        Tm = np.stack([T.ravel() for T in sp.tensors], 1)
        Yv = C.target_tensor(N).ravel()
        r0 = A.fmpz(Tm).rank(); r1 = A.fmpz(np.concatenate([Tm, Yv[:, None]], 1)).rank()
        out['pruned'] = dict(r=len(keep), src=[x.get('src') for x in keep], shapes=[(x['u'], x['v']) for x in keep],
                             final_budget_found=rp['found'], final_best_height=rp['best_height'],
                             probes_tried=rp['probes_tried'], Y_in_span=bool(r1 == r0), log=log)
        print('PRUNED', out['pruned']['r'], out['pruned']['src'], 'Y in span', r1 == r0, 'final found', rp['found'], flush=True)
    out['seconds'] = round(time.time() - t_start, 1)
    out['result'] = dict(r_at_failure=last['r'] if last['stop'] == 'separator_failed' else None,
                         r_pruned=out.get('pruned', {}).get('r'), Y_in_span_pruned=out.get('pruned', {}).get('Y_in_span'),
                         stop=last['stop'], heights_along_way=[x['best_height'] for x in out['rounds']])
    fn.write_text(json.dumps(out, indent=1, default=jsonable))
    print('DONE', fn.name, out['result'], out['seconds'], flush=True)


if __name__ == '__main__':
    a = sys.argv
    main(int(a[1]), a[2], a[3], int(a[4]), int(a[5]) if len(a) > 5 else None)
