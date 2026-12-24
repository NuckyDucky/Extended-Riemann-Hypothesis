"""Controls.  Usage: python -B run_controls.py W
 (a) the exact 2^w-term decomposition of Y must block every two-sided test (Y in span: proof by identity);
     the separator is run on it with the final budget and must report nothing;
 (b) the decomposition minus one term (each term in turn): does the separator find a witness?
 (c) the Dense lists of ../dense_projection/results_w{W}.json: the separator must find witnesses.
Writes controls_w{W}.json.  Computation, not proof."""
import sys, json, time
from pathlib import Path
import numpy as np
import adv_lib as A
from run_game import budget_for, jsonable

HERE = Path(__file__).parent
C = A.C
sys.path.insert(0, str(A.DP))
import run_dense_projection as RDP   # noqa: E402


def small_budget(w):
    if w <= 4:
        return budget_for(w)
    return dict(max_each=300, keep_per_family=10, exact_per_family=2, exact_total=6, kernel=False, am_restarts=0)


def main(w):
    rng = np.random.default_rng(777 + w)
    N = 1 << w
    out = dict(w=w, N=N)
    t0 = time.time()
    dec = A.decomposition(w)
    Ysum = sum(C.full_tensor(t) for t in dec)
    out['decomposition'] = dict(r=len(dec), sums_to_Y=bool(np.array_equal(Ysum, C.target_tensor(N))))
    if w <= 4:
        sep = A.Separator(dec, w, rng)
        rp = A.run_separator(sep, rng, budget_for(w, final=True) if w <= 3 else budget_for(w))
        out['decomposition'].update(separator_found=rp['found'], probes_tried=rp['probes_tried'],
                                    escapes_numerical=rp['escapes_numerical'],
                                    am_min_obj=min(rp['am']['objs']) if rp['am'] else None, seconds=rp['seconds'])
        print('dec full: found', rp['found'], rp['probes_tried'], flush=True)
        minus = []
        idx = range(len(dec)) if w <= 3 else rng.choice(len(dec), 6, replace=False)
        for j in idx:
            sub = [t for k, t in enumerate(dec) if k != j]
            sp = A.Separator(sub, w, rng)
            rp = A.run_separator(sp, rng, budget_for(w))
            b = rp['witnesses'][0] if rp['witnesses'] else None
            minus.append(dict(removed=int(j), shape=(dec[j]['u'], dec[j]['v']), found=rp['found'], height=rp['best_height'],
                              family=b['family'] if b else None, F=b['F'].tolist() if b and N <= 8 else None,
                              H=b['H'].tolist() if b and N <= 8 else None))
            print('dec minus', j, rp['found'], rp['best_height'], b['family'] if b else None, flush=True)
        out['decomposition_minus_one'] = minus
    # Dense lists
    res = json.loads((A.DP / ('results_w%d.json' % w)).read_text())
    dense = [e for e in res['lists'] if e['dense']['dense']]
    if w >= 5:
        dense = dense[:6]
    rows = []
    for e in dense:
        m = e['meta']
        kw = {k: m[k] for k in ('seed', 'hash_count', 'dense_count') if k in m} if m['family'] == 'dec14' else \
            {k: m[k] for k in ('r', 'seed', 'p')}
        terms, meta = RDP.build(w, m['family'], kw)
        sp = A.Separator(terms, w, rng)
        rp = A.run_separator(sp, rng, small_budget(w))
        b = rp['witnesses'][0] if rp['witnesses'] else None
        rows.append(dict(family=m['family'], kw=kw, r=len(terms), found=rp['found'], height=rp['best_height'],
                         witness_family=b['family'] if b else None, verified=b['verify']['ok'] if b else None,
                         seconds=rp['seconds']))
        print('dense', m['family'], kw, rp['found'], rp['best_height'], b['family'] if b else None, flush=True)
    out['dense_lists'] = rows
    out['dense_all_found'] = all(r['found'] for r in rows)
    out['seconds'] = round(time.time() - t0, 1)
    (HERE / ('controls_w%d.json' % w)).write_text(json.dumps(out, indent=1, default=jsonable))
    print('DONE controls', w, out['dense_all_found'], out['seconds'], flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]))
