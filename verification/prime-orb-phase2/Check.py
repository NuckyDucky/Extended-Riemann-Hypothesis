"""Verify source hashes and recompute the Phase II dependency counts offline.

Python 3.10 or newer. This reads exported graphs and does not invoke Lean.
"""
from pathlib import Path
import csv, json, hashlib, sys, zlib
from collections import Counter
from itertools import combinations
from importlib.util import spec_from_file_location, module_from_spec

if not __debug__:
    raise SystemExit('Run without -O')
ROOT = Path(__file__).resolve().parent
WEB = ROOT/'work/orb-librarian-web-audit29'
BASE = ROOT/'work/orb-phase2-29/schedules'
ORIGINAL = 'OAI.NumberTheory.Transcendence.Tensor.'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def table(path):
    with path.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def sources():
    rows = table(ROOT/'Sources.tsv')
    assert len(rows)==len({r['path'] for r in rows})
    batches = json.loads((ROOT/'EngineRuns.json').read_bytes())
    engine = {n: (g['run'],val['sha256']) for g in batches.values()
              for n,val in g['modules'].items() if not val['upstream']}
    cylinder = json.loads((ROOT.parent/'orb-cylinder/Proofs.json').read_bytes())['sources']
    reports = json.loads((ROOT/'Axioms.json').read_bytes())
    flags = Counter()
    for r in rows:
        f=(ROOT/r['path']).resolve()
        assert f.is_relative_to(ROOT.parent)
        h=sha(f)
        assert h==r['source_sha256'],f
        passed=set(r['evidence'].split('+'))
        flags.update(passed)
        if 'draft' in passed:
            assert f.suffix=='.txt' and len(passed)==1
        else:
            assert f.name==r['module']+'.lean'
        if 'engine' in passed:
            assert engine[r['module']]==(r['prior_run'],r['local_sha256'])
        if 'cylinder-2' in passed:
            assert cylinder[r['module']]['sha256']==h
        if 'local' in passed:
            assert len(r['local_olean_sha256'])==64
        if r['path'] in reports:
            report=reports[r['path']]
            lines=(ROOT/report['report']).read_text('utf8').splitlines()[1:]
            assert len(lines)==report['queries']
            for line in lines:
                _,ax=line.split('\t')
                assert ax=='none' or {s.strip() for s in ax.split(',') if s.strip()}<=ALLOWED
    print('Source records', len(rows), 'overlapping evidence',dict(flags))
    print('Files with selected local axiom outputs',len(reports))


def cylinder():
    """Check the unchanged public Actions artifacts without extracting files."""
    from zipfile import ZipFile
    import re

    snapshots = {
        '52448391753': ('dbc76338d1ebd8ddf040eb0bc9c9541e60d08182',
                        'f4b48822cf62281f6f600140c6b50001d933122f6a06d5824d5ce9e0def7828a'),
        '52451259566': ('e8e8421a339522eddff219697e01157344981134',
                        'b8e856319b29852f8954b71660155077ff91fac3655bb50c8e7d81d786a5d0ed'),
    }
    plan = json.loads((ROOT.parent/'orb-cylinder/Proofs.json').read_bytes())
    query = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
    for run, (commit, digest) in snapshots.items():
        folder = ROOT/'work/orb-phase2-29/host/results'/run
        summary = json.loads((folder/'checked.json').read_bytes())
        archive = folder/'cylinder-evidence.zip'
        assert sha(archive) == digest and summary['digest'] == 'sha256:' + digest
        with ZipFile(archive) as z:
            assert len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None
            evidence = json.loads(z.read('evidence.json'))
            report = json.loads(z.read('report.json'))
            selected = json.loads(z.read('Proofs.json'))
            assert hashlib.sha256(z.read('Proofs.json')).hexdigest() == evidence['plan']
            assert evidence['commit'] == summary['commit'] == commit
            assert evidence['run'] == summary['run'] == run and not evidence['errors']
            assert evidence['compiler'] == '8ace68f13a4e75a6379035dc8cb6366221ca8c1d'
            assert report['lean'] == 'leanprover/lean4:v4.37.0'
            assert evidence['mathlib'] == report['mathlib'] == 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
            batch = selected['sources']
            assert batch == {n: plan['sources'][n] for n in batch}
            if run == '52451259566':
                assert selected == plan
            assert selected['batches'] == summary['batches']
            roots = list(dict.fromkeys(n for group in selected['batches'].values() for n in group))
            assert report['joint_import']['roots'] == roots and len(roots) == summary['roots']
            assert report['joint_import']['returncode'] == 0
            assert set(report['modules']) == set(batch)
            assert report['counts'] == {'passed': len(batch)}
            assert report['replay'] == summary['replay'] and report['replay']['modules'] == len(batch)
            assert len(z.read('logs/modules.txt').splitlines()) == report['loaded_modules'] == summary['loaded']
            assert len(z.read('logs/theorems.txt').splitlines()) == report['public_theorems'] == summary['public_theorems']
            marker = f"KERNEL_REPLAY {len(batch)} modules, {report['replay']['declarations']} declarations"
            assert marker in z.read('logs/replay.log').decode('utf8').splitlines()
            proofs = {n for n, d in batch.items() if d['path'].startswith('verification/orb-cylinder/proofs/')}
            assert set(evidence['reports']) == set(summary['names']) == proofs
            assert len(proofs) == summary['files']
            assert sum(map(len, summary['names'].values())) == summary['queries']
            for n, d in batch.items():
                item = report['modules'][n]
                assert item['status'] == 'passed' and item['returncode'] == 0
                assert set(item['dependencies']) <= batch.keys()
                assert item['sha256'] == d['sha256'] and item['path'] == d['path']
                raw = z.read('logs/' + n + '.log')
                assert b'sorryAx' not in raw and b'declaration uses ' + bytes([96]) + b'sorry' not in raw
                rows = query.findall(raw.decode('utf8'))
                assert {a.strip() for _, ax in rows for a in ax.split(',') if a.strip()} <= ALLOWED
                if n in proofs:
                    rec = evidence['reports'][n]
                    assert rec['source'] == d['sha256'] and not rec['extra_axioms']
                    assert rec['log'] == hashlib.sha256(raw).hexdigest()
                    assert [name for name, _ in rows] == rec['names'] == summary['names'][n]
                    assert len(rows) == d['queries']
                    assert item['warnings'] == summary['warnings'].get(n, 0)
        print('Verified Actions run', run, 'modules', len(batch), 'reports', summary['queries'])

def graph():
    spec=spec_from_file_location('graph_reader',WEB/'WebIndependent.py')
    reader=module_from_spec(spec)
    spec.loader.exec_module(reader)
    meta=json.loads((WEB/'Web.pin.json').read_bytes())
    assert meta['raw_sha256']=='361073476af224554c5e60325bea9a30e1b8e957d2cdb59d2a98bb8878546865'
    g=reader.Graph(WEB/'Web.edges.z',meta)
    audit=json.loads((WEB/'WebAudit.json').read_bytes())
    suppliers=BASE/'alternate/Suppliers.tsv'
    assert sha(suppliers)==audit['slots_reference']
    slots={r['name'] for r in table(suppliers) if r['published']=='1'}
    outside={ORIGINAL+'Diagonal.'+t.split('\t')[1] for t in
             (BASE/'outside.tsv').read_text('utf-8-sig').splitlines() if '\tEpic\t' in t}
    assert len(slots)==3849 and len(outside)==55
    rows=table(WEB/'WebTensor.tsv')
    hits={}
    for n in meta['targets']:
        r=audit['closures'][n]
        reached=g.closure(n)
        tensor={s for s in reached if g.owner[s].startswith(ORIGINAL)}
        assert {s for s in reached if g.kind[s]=='axiom'}==ALLOWED
        assert len(reached)==r['reached_with_root'] and not r['missing']
        assert reader.names_hash(reached)==r['full_set_sha256']
        assert tensor=={s['name'] for s in rows if s[n]=='1'}
        assert len(tensor)==r['tensor'] and len(reached&slots)==r['slots']
        assert len(reached&outside)==r['epic']
        hits[n]=reached
        print(n,len(reached),len(tensor),len(reached&slots),len(reached&outside))
    assert len(audit['comparisons'])==66
    for row in audit['comparisons']:
        a,b=hits[row['left']],hits[row['right']]
        assert len(a&b)==row['full_common']
        assert {s for s in a-b if g.owner[s].startswith(ORIGINAL)}==set(row['left_only'])
        assert {s for s in b-a if g.owner[s].startswith(ORIGINAL)}==set(row['right_only'])
    ext=json.loads((WEB/'ExitSummary29.json').read_bytes())
    first=table(WEB/'FirstExits29.tsv')
    matched={}
    for tag,x in ext['roots'].items():
        root=x['root']
        reached=g.closure(root)
        assert len(reached)==x['full'] and reader.names_hash(reached&slots)==x['slot_sha256']
        seen={g.index[root]:0}
        todo=list(seen)
        edges=set()
        for i in todo:
            for j in g.adj[i]:
                if g.name[j] in slots:
                    edges.add((g.name[i],g.name[j]))
                elif j not in seen:
                    seen[j]=seen[i]+1
                    todo.append(j)
        assert len(edges)==x['first_edges'] and len({t for _,t in edges})==x['first_targets']
        assert len(seen)==x['non_slot_reachable']
        actual=set()
        for r in first:
            if not r[tag+'_path']:continue
            walk=r[tag+'_path'].split(' → ')
            a,b=r['caller'],r['supplier']
            assert walk[0]==root and walk[-2:]==[a,b]
            assert len(walk)-1==int(r[tag+'_length'])==seen[g.index[a]]+1
            assert all(s not in slots and g.index[t] in g.adj[g.index[s]] for s,t in zip(walk,walk[1:]))
            actual.add((a,b))
        assert actual==edges
        matched[tag]=reached&slots
    assert matched['web']==matched['barrier'] and len(matched['web'])==3833
    assert matched['old']-matched['web']=={r['name'] for r in table(WEB/'OldOnly16.tsv')}
    print('All 66 pairs and all first-entry edges checked')

if __name__=='__main__':
    sources()
    cylinder()
    graph()
