"""List-level adversary for small r.  Usage: python -B run_smallr.py W R1,R2,... [restarts] [steps]
Simulated annealing over lists of r legal products (entries in {-1,0,1}, u+v = w) minimising
the number of escaping probes (both sides) on a fixed probe set.  Moves: swap in a pool product
(subproducts of gauged exact decompositions, blind products, random products) or flip one face entry.
A list reaching 0 escapes on the probe set is handed to the full separator (final budget).
Writes smallr_w{W}.json.  Heuristic search: a failure to block says nothing about all lists."""
import sys, json, time
from pathlib import Path
import numpy as np
import adv_lib as A
from run_game import budget_for, jsonable

HERE = Path(__file__).parent
C = A.C


def probe_set(N, rng, size):
    fams = A.fam_structured(N, rng, max_each=size)
    P = np.concatenate([fams[k] for k in ('E_aa', 'E_aa+-E_ac', "E_aa-E_cc'", 'E_aa+E_cc', 'perm_diff', 'random_sparse')])
    if len(P) > size:
        P = P[rng.choice(len(P), size, replace=False)]
    return P


def n_escapes(terms, w, P, rng):
    sep = A.Separator(terms, w, rng)
    return int((sep.screen(P, 'F') > 1e-9).sum() + (sep.screen(P, 'H') > 1e-9).sum())


def mutate(t, rng):
    t2 = dict(t)
    k = 'ABCD'[int(rng.integers(4))]
    X = t[k].copy()
    idx = tuple(int(rng.integers(s)) for s in X.shape)
    X[idx] = int(rng.choice([v for v in (-1, 0, 1) if v != X[idx]]))
    t2[k] = X
    t2['src'] = 'mut(%s)' % t.get('src', '?')[:20]
    return t2


def main(w, rs, restarts=4, steps=1500):
    rng = np.random.default_rng(4242 + w)
    N = 1 << w
    P = probe_set(N, rng, 1500 if w <= 2 else 1000)
    extra = A.transpose_products(w) if w % 2 == 0 else []
    pool = A.candidate_pool(w, rng, n_gauges=60 if w <= 2 else 30, n_random=100, extra=extra)
    out = dict(w=w, N=N, probes_per_side=len(P), pool=len(pool), restarts=restarts, steps=steps, runs=[])
    fn = HERE / ('smallr_w%d.json' % w)
    for r in rs:
        for rs_ in range(restarts):
            t0 = time.time()
            cur = [pool[i] for i in rng.choice(len(pool), r, replace=False)]
            e = n_escapes(cur, w, P, rng)
            best, best_e = list(cur), e
            T0 = max(1.0, e / 20)
            for s in range(steps):
                temp = T0 * (1 - s / steps) + 1e-3
                new = list(cur)
                j = int(rng.integers(r))
                new[j] = mutate(cur[j], rng) if rng.random() < 0.5 else pool[int(rng.integers(len(pool)))]
                if not np.any(C.full_tensor(new[j])):
                    continue
                e2 = n_escapes(new, w, P, rng)
                if e2 <= e or rng.random() < np.exp(-(e2 - e) / temp):
                    cur, e = new, e2
                    if e < best_e:
                        best, best_e = list(cur), e
                if best_e == 0:
                    break
            rec = dict(r=r, restart=rs_, best_escapes=best_e, of=2 * len(P), steps_done=s + 1,
                       best_src=[t.get('src') for t in best], seconds=round(time.time() - t0, 1))
            if best_e == 0:
                sep = A.Separator(best, w, rng)
                rp = A.run_separator(sep, rng, budget_for(w, final=True))
                rec['full_separator_found'] = rp['found']
                rec['full_separator_height'] = rp['best_height']
                rec['full_separator_family'] = rp['witnesses'][0]['family'] if rp['witnesses'] else None
                Tm = np.stack([T.ravel() for T in sep.tensors], 1)
                Yv = C.target_tensor(N).ravel()
                rec['Y_in_span'] = bool(A.fmpz(np.concatenate([Tm, Yv[:, None]], 1)).rank() == A.fmpz(Tm).rank())
                if not rp['found']:
                    rec['faces'] = [{k: t[k].tolist() for k in 'ABCD'} | dict(u=t['u'], v=t['v']) for t in best]
            out['runs'].append(rec)
            print(rec, flush=True)
            fn.write_text(json.dumps(out, indent=1, default=jsonable))
    out['min_escapes_by_r'] = {str(r): min(x['best_escapes'] for x in out['runs'] if x['r'] == r) for r in rs}
    fn.write_text(json.dumps(out, indent=1, default=jsonable))
    print('DONE', out['min_escapes_by_r'], flush=True)


if __name__ == '__main__':
    a = sys.argv
    main(int(a[1]), [int(x) for x in a[2].split(',')], int(a[3]) if len(a) > 3 else 4, int(a[4]) if len(a) > 4 else 1500)
