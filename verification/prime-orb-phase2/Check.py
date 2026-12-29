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
    graph()
