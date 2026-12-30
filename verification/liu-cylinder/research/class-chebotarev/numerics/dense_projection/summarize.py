"""Collect results_w*.json and the Dec 14 full-size results into summary.json."""
import json
from pathlib import Path

HERE = Path(__file__).parent


def list_id(m):
    if m['family'] == 'dec14':
        return 'dec14 seed=%d hash=%d dense=%d' % (m['seed'], m['hash_count'], m['dense_count'])
    return 'rand seed=%d r=%d p=%s' % (m['seed'], m['r'], m['p'])


def main():
    out = dict(widths={}, note='computation, not proof')
    for p in sorted(HERE.glob('results_w*.json')):
        R = json.loads(p.read_text())
        w, N = R['w'], R['N']
        rc_path = HERE / ('recheck_w%d.json' % w)
        recheck = {}
        if rc_path.exists():
            for rec in json.loads(rc_path.read_text())['lists']:
                recheck[json.dumps(rec['list'], sort_keys=True)] = rec
        def key(m):
            kw = (dict(family='dec14', seed=m['seed'], hash_count=m['hash_count'], dense_count=m['dense_count'])
                  if m['family'] == 'dec14' else dict(family='rand', r=m['r'], seed=m['seed'], p=m['p']))
            return json.dumps(kw, sort_keys=True)
        reclassified = [k for k, v in recheck.items() if v['counterexample']]
        rows = []
        for e in R['lists']:
            if not e['dense']['dense'] or 'project' not in e:
                continue
            pr = e['project']
            ts = e.get('two_sided', {})
            ok_ts = {k: v['max_f'] for k, v in ts.items() if v.get('found') and v['verify']['ok']}
            blocked = [k for k, v in ts.items() if v.get('blocked')]
            g = e.get('general') or {}
            row = dict(list=list_id(e['meta']), r=e['meta']['r'],
                       shapes=sorted(set((t['u'], t['v']) for t in e['meta']['terms'])),
                       unit_dense_check=('exhaustive' if e['dense'].get('dense_check_exhaustive') else
                                         'products %s, columns %s' % (e['dense']['products']['mode'], e['dense']['columns']['mode'])),
                       threshold_rank=N // 2)
            rc = recheck.get(key(e['meta']))
            row['sparse_rank_one_recheck'] = None if rc is None else dict(min_rank=rc['min_rank'], checked=rc['checked'],
                                                                         not_dense=rc['counterexample'])
            us = e['dense'].get('columns', {}).get('unit_search')
            row['unit_search_best_rank'] = None if us is None else us['best_rank']
            for B in (1, 2):
                b = pr['B%d' % B]
                row['B%d' % B] = dict(best_rank=b['best_rank'], method=b['best_method'], height=b['best_F_height'],
                                      separating=b['separating'],
                                      witness=(None if not b.get('lifted_witness') else
                                               dict(ok=b['lifted_witness']['all_zero'] and b['lifted_witness']['target_pairing'] != 0,
                                                    max_entry=b['lifted_witness']['max_entry'])))
            s3 = pr.get('S3_subspace_any_height') or {}
            row['S3_subspaces'] = dict(tested=s3.get('tested'), feasible=s3.get('feasible'),
                                       min_height=s3.get('min_height_found'))
            a = pr.get('S4_als_real') or {}
            row['S4_als'] = dict(best_tail_ratio=a.get('best_ratio'), trace_fraction=a.get('best_trace_fraction'))
            row['two_sided'] = dict(best_max_f=min(ok_ts.values()) if ok_ts else None,
                                    best_F=(min(ok_ts, key=ok_ts.get) if ok_ts else None),
                                    per_F=ok_ts, blocked=blocked)
            row['general'] = dict(height=g.get('height'), verified=(g.get('verify') or {}).get('ok'),
                                  collision=g.get('collision'), lll_min_height=g.get('lll_min_height'))
            rows.append(row)
        out['widths'][str(w)] = dict(N=N, candidates=R['n_candidates'], dense=R['n_dense'] - len(reclassified),
                                     dense_before_recheck=R['n_dense'], reclassified_not_dense_by_recheck=len(reclassified),
                                     recheck_family=(json.loads(rc_path.read_text())['family'] if rc_path.exists() else None),
                                     searched=len(rows), dense_check_mode=R['dense_check_mode'],
                                     any_project_separation=any(r['B1']['separating'] or r['B2']['separating'] for r in rows),
                                     best_project_rank_B1=[r['B1']['best_rank'] for r in rows],
                                     best_project_rank_B2=[r['B2']['best_rank'] for r in rows],
                                     two_sided_best_max_f=[r['two_sided']['best_max_f'] for r in rows],
                                     general_height=[r['general']['height'] for r in rows],
                                     lists=rows, seconds=R['seconds'])
    for name in ('results_dec14_fullsize.json', 'results_dec14_case5_project.json'):
        p = HERE / name
        if p.exists():
            out[name[:-5]] = json.loads(p.read_text())
    (HERE / 'summary.json').write_text(json.dumps(out, indent=1))
    for w, d in out['widths'].items():
        print(w, 'N', d['N'], 'cand', d['candidates'], 'dense', d['dense'], '(reclass', d['reclassified_not_dense_by_recheck'], ') searched', d['searched'],
              'B1', d['best_project_rank_B1'], 'B2', d['best_project_rank_B2'], 'thr', d['N'] // 2,
              '2side', d['two_sided_best_max_f'], 'gen', d['general_height'])


if __name__ == '__main__':
    main()
