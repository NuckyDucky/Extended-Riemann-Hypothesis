"""Read-only local evidence check. No Lean jobs, network or catalogue mutations."""
import hashlib, json, re
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text(encoding='utf-8-sig'))
std = {'propext', 'Classical.choice', 'Quot.sound'}
grid = load(D/'grid/GridPin.json')
pool = Path(grid['manifest']).parents[1]/'objects437'
assert sha(grid['manifest']) == grid['sha256']
gm = load(grid['manifest'])
for k, v in gm['lib'].items():
    obj = Path(grid['project_lib'])/k
    assert obj.samefile(pool/v[:2]/v) and sha(obj) == v, k
reports = 0
names = []
for folder,mod,file,pin,count in [
        ('','MellinFilter31','Check3.log','hankel/FilterPin.json',7),
        ('hankel','RawHankel31','Check2.log','grid/HankelPin.json',7),
        ('grid','UnitGrid31','Check3.log','grid/GridPin.json',6)]:
    d = D/folder
    w = load(d/'Workflow.json')
    p = load(D/pin)
    m = load(p['manifest'])
    assert sha(p['manifest']) == p['sha256']
    assert p['revision'] == w['loaded']['revision'] == m['revision']
    assert w['loaded']['matched'] and w['receipt']['state'] == 'matched'
    assert w['state'] == 'complete' and w['safe_to_start_audit'] and w['graph']['state'] == 'ready'
    assert w['module'] == mod and w['selection']['module'] == mod
    assert sha(w['evidence']['receipt']) == w['receipt']['sha256']
    receipt = load(w['evidence']['receipt'])
    assert receipt == load(w['evidence']['capture'])
    assert sha(d/(mod+'.lean')) == m['source'][mod+'.lean'] == receipt['sha256'] == w['source_sha256']
    obj = mod+'.olean'
    assert receipt['parts'][obj] == m['lib'][obj] == gm['lib'][obj]
    libs = load(D/'Inputs.json') if not folder else (
        load(d/'FilterPin.json')['project_libs'] if folder == 'hankel' else load(d/'CheckInputs.json'))
    assert [Path(x) for x in receipt['libraries']] == [Path(x) for x in libs]
    log = (d/file).read_text(encoding='utf-8-sig')
    assert '8ace68f13a4e75a6379035dc8cb6366221ca8c1d' in log
    assert not any(b in log for b in (': error',': warning','sorryAx'))
    seen = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log,re.M)
    assert len(seen) == count
    for name, axs in seen:
        assert set(axs.split(', ')) == std
        names.append(name)
    reports += len(seen)
assert reports == len(set(names)) == 20
tao = load(D/'TaoPin.json')
assert sha(tao['manifest']) == tao['sha256']
assert sha(Path(tao['project_lib'])/'Tao31.olean') == gm['lib']['Tao31.olean']
assert sha(D.parent/'ellipse-research31/tao/Tao31.lean') == load(tao['manifest'])['source']['Tao31.lean']
for key in ('MellinRootPeeling','MellinCylinderRotation'):
    k = 'SuperZeta/'+key+'.olean'
    path = D.parents[1]/'L37/day19/joint-project20/lib'/k
    assert sha(path) == gm['lib'][k]
results = {}
for f in ('FiniteAudit','hankel/RawAudit','grid/GridAudit','grid/WindowAudit','grid/ValidAudit',
          'grid/DataAudit','grid/RatioAudit','grid/DecodeAudit'):
    a = load(D/(f+'.json'))
    assert a['graph_complete'] and not a['truncated'] and a['missing_count']==0
    assert set(a['graph_axioms']) == std and a['graph_axiom_policy']=='pass'
    assert not a['forbidden_hits'] and not a.get('disallowed')
    workflow = load((D/f).parent/'Workflow.json')
    assert a['revision'] == workflow['loaded']['revision']
    assert a['graph_sha256'] == workflow['graph']['sha256']
    if f.startswith('grid/'):
        assert a['revision'] == grid['revision']
    if f in ('grid/RatioAudit','grid/DataAudit','grid/DecodeAudit'):
        for sym in ('QuartetShiftContinuation.upper','MellinFilter31.poles','MellinRootPeeling.successiveReadings'):
            t = a['target_paths']['targets']['SuperZeta.'+sym]
            assert t['in_graph'] and t['forbidden'] and not t['reachable']
    if f in ('FiniteAudit','hankel/RawAudit','grid/GridAudit','grid/DataAudit'):
        assert a['required_status']=='found'
    results[a['name']] = a['reached']
assert load(D/'Balls.json')['rows'] == load(D/'Balls960.json')['rows']
print(json.dumps(dict(reports=reports,hardlinks=len(gm['lib']),toolchain=gm['toolchain'],
    audits=results,revision=grid['revision'],replayed=grid['replayed'],
    pdf={p.name:sha(p) for p in sorted((D/'papers').glob('*.pdf'))},
    sources={p.name:sha(p) for p in sorted(D.rglob('*.lean'))}),indent=2))
