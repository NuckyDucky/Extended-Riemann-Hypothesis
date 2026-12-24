"""Collect game_*.json, controls_*.json, smallr_*.json into summary.json.  Computation, not proof."""
import json, glob
from pathlib import Path

HERE = Path(__file__).parent
out = dict(games=[], controls={}, smallr={})
for f in sorted(glob.glob(str(HERE / 'game_w*.json'))):
    d = json.loads(Path(f).read_text())
    rounds = d['rounds']
    last = rounds[-1]
    res = d.get('result')
    out['games'].append(dict(
        file=Path(f).name, w=d['w'], start=d['start'], mode=d['mode'], rcap=d['rcap'],
        finished=res is not None,
        r_reached=last['r'], stop=last.get('stop'),
        r_at_failure=None if res is None else res['r_at_failure'],
        r_pruned=None if res is None else res.get('r_pruned'),
        Y_in_span_pruned=None if res is None else res.get('Y_in_span_pruned'),
        pruned_src=d.get('pruned', {}).get('src'),
        heights=[x['best_height'] for x in rounds],
        witness_families=[x['best']['family'] if x['best'] else None for x in rounds],
        added_src=[x.get('added', {}).get('src') for x in rounds],
        blocking=last.get('blocking'), exact_recheck=last.get('exact_recheck'),
        probes_tried_at_failure=last['probes_tried'] if not last['found'] else None,
        scales=d['scales']))
for f in sorted(glob.glob(str(HERE / 'controls_w*.json'))):
    d = json.loads(Path(f).read_text())
    out['controls'][str(d['w'])] = dict(
        decomposition=d['decomposition'],
        minus_one=[(m['removed'], m['shape'], m['found'], m['height']) for m in d.get('decomposition_minus_one', [])],
        dense_lists=len(d['dense_lists']), dense_all_found=d['dense_all_found'],
        dense_heights=sorted({x['height'] for x in d['dense_lists'] if x['height'] is not None}),
        dense_verified=all(x['verified'] for x in d['dense_lists'] if x['found']))
for f in sorted(glob.glob(str(HERE / 'smallr_w*.json'))):
    d = json.loads(Path(f).read_text())
    by = {}
    for x in d['runs']:
        by.setdefault(str(x['r']), []).append(x['best_escapes'])
    out['smallr'][str(d['w'])] = dict(probes_per_side=d['probes_per_side'], min_escapes_by_r={k: min(v) for k, v in by.items()},
                                      restarts_by_r={k: len(v) for k, v in by.items()}, of=2 * d['probes_per_side'])
(HERE / 'summary.json').write_text(json.dumps(out, indent=1))
for g in out['games']:
    print(g['w'], g['start'], g['mode'], 'finished' if g['finished'] else 'RUNNING', 'r_reached', g['r_reached'], 'stop', g['stop'],
          'fail_at', g['r_at_failure'], 'pruned', g['r_pruned'], g['pruned_src'], 'Yspan', g['Y_in_span_pruned'], 'heights', g['heights'])
print(json.dumps(out['controls'], default=str)[:1500])
print(out['smallr'])
