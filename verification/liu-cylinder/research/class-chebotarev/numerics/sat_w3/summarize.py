"""Collect all runs into results/summary_r7_f2.json and results/summary_r7_f2.tsv (one row per mix)."""
import os, re, ast, json, glob
here = os.path.dirname(os.path.abspath(__file__))
sys_path = here
import sys; sys.path.insert(0, here)
from subst_lemma import enumerate_7, excluded
EXCL = json.load(open(os.path.join(here, 'results', 'exclusions.json')))

def last_record(fn):
    rec = None
    for line in open(fn, errors='replace'):
        line = line.strip()
        if line.startswith('{') and "'result'" in line:
            try:
                rec = ast.literal_eval(line)
            except Exception:
                pass
    return rec

sizes = {}
for line in open(os.path.join(here, 'sizes_r7.tsv')):
    if line.startswith('mix'):
        continue
    m, nv, nc, nx = line.rstrip("\n").split("\t")[:4]
    sizes[m] = dict(vars=int(nv), clauses=int(nc), xor_constraints=int(nx))

runs = {}
for fn in glob.glob(os.path.join(here, 'logs', 'w3_*.log')):
    name = os.path.basename(fn)[:-4]
    mm = re.match(r'w3_(\d)-(\d)-(\d)-(\d)_(cms|cadical)(.*)$', name)
    if not mm:
        continue
    mix = tuple(int(mm.group(i)) for i in range(1, 5))
    key = str(min(mix, mix[::-1]))
    rec = last_record(fn)
    runs.setdefault(key, []).append(dict(run=name, solver=mm.group(5), variant=mm.group(6).strip('_') or 'sym',
                                         result=(rec or {}).get('result', 'RUNNING/none'),
                                         seconds=(rec or {}).get('solve_s'), note=(rec or {}).get('note')))
anz = {}
for fn in glob.glob(os.path.join(here, 'logs', 'anz_*.log')):
    name = os.path.basename(fn)[:-4]
    rec = last_record(fn)
    anz[name] = dict(result=(rec or {}).get('result', 'RUNNING/none'), seconds=(rec or {}).get('solve_s'),
                     verified=(rec or {}).get('verified_by_einsum'), note=(rec or {}).get('note'))
pat_mix = {}
for name in anz:
    mm = re.match(r'anz_([fo]\d\d(?:-[fo]\d\d)*)_', name)
    if not mm or 'ctrl' in name:
        continue
    cnt = [0] * 4
    for p in mm.group(1).split('-'):
        cnt[3 - int(p[1])] += 1 if p[0] == 'f' else 3
    t = tuple(cnt); pat_mix.setdefault(str(min(t, t[::-1])), []).append(name)

rows = []
for mix in enumerate_7():
    key = str(mix)
    lem = excluded(mix)
    rs = runs.get(key, [])
    full = [r for r in rs if r['variant'] == 'sym']
    split = [r for r in rs if r['variant'].startswith('rho') or r['variant'].startswith('hfix')]
    nosym = [r for r in rs if r['variant'] == 'nosym']
    status = 'UNKNOWN'
    if any(r['result'] == 'SAT' for r in rs):
        status = 'SAT'
    elif any(r['result'] == 'UNSAT' for r in full + nosym):
        status = 'UNSAT (solver)'
    if status == 'UNKNOWN' and split and any(r['result'] == 'UNSAT' for r in split):
        status = 'partial (some split cases UNSAT)'
    rows.append(dict(mix=key, size=sizes.get(key), solver_status=status, lemma_excluded=bool(EXCL.get(key)), lemma=EXCL.get(key),
                     full_runs=full, rho_split_runs=sorted(split, key=lambda r: r['variant']), nosym_runs=nosym,
                     ansatz=[dict(name=n, **anz[n]) for n in pat_mix.get(key, [])]))
json.dump(dict(rows=rows, ansatz_all=anz), open(os.path.join(here, 'results', 'summary_r7_f2.json'), 'w'), indent=1)
with open(os.path.join(here, 'results', 'summary_r7_f2.tsv'), 'w') as f:
    f.write('mix(#30,#21,#12,#03)\tvars\tclauses\txors\tsolver_status\texcluded_by_lemma(F2,F3)\tfull runs\trho/hfix splits\tnosym\tZ3 ansatz\n')
    fmt = lambda rr: '; '.join(f"{r['solver']}{'' if r['variant'] in ('sym', 'nosym') else ' ' + r['variant']}:{r['result']}@{r['seconds']}s" for r in rr)
    for r in rows:
        s = r['size'] or {}
        f.write(f"{r['mix']}\t{s.get('vars')}\t{s.get('clauses')}\t{s.get('xor_constraints')}\t{r['solver_status']}\t{'+'.join(x['reason'] for x in r['lemma']) if r['lemma'] else 'no'}\t"
                f"{fmt(r['full_runs'])}\t{fmt(r['rho_split_runs'])}\t{fmt(r['nosym_runs'])}\t"
                f"{'; '.join(a['name'] + ':' + a['result'] + '@' + str(a['seconds']) + 's' for a in r['ansatz'])}\n")
for r in rows:
    print(r['mix'], r['solver_status'], ('EXCL:' + '+'.join(x['reason'].split(' (')[0] for x in r['lemma'])) if r['lemma_excluded'] else 'open',
          [(x['solver'], x['variant'], x['result'], x['seconds']) for x in r['full_runs'] + r['rho_split_runs'] + r['nosym_runs']],
          [(a['name'][4:], a['result']) for a in r['ansatz']])
