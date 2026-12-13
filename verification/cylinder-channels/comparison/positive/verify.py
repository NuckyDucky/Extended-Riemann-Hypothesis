"""Verify positive-scale records, prepare pinned Lean sources, or rebuild them."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from graphlib import TopologicalSorter
from pathlib import Path

base = Path(__file__).resolve().parent
evidence = base / 'evidence'
standard = {'propext', 'Classical.choice', 'Quot.sound'}
root = 'CylinderAny'
target = 'FieldTarget.PrimePairs.CylinderAny.supplied_erh'
scale = 'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale'
commit = '0a7d702ba75db81ba09de7600adeefcd637588c1'
lean_commit = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
required = ['FieldTarget.'+n for n in [
    'PrimePairs.AnySelector.common_signal','OrbitTogether.synchronized','OrbitFieldPowers.frequent',
    'OrbitGauss.all','OrbitAny.rounded','CylinderComparison.no_excess','OrbitFrob.chebotarev',
    'OrbitCeiling.prices','OrbitSurplus.one_digit','PrimePairs.CylinderDet.exact_scale_pass',
    'PrimePairs.SpireReader.matrix_decoded']] + ['CylinderBand.Twelve.row_dot','SuperZeta.Moments.observations_exist']
field_required = ['FieldTarget.'+n for n in [
    'OrbitResidues.vanishing','OrbitAllPowers.no_pole','OrbitAllPowers.all_exponents',
    'OrbitAllPowers.simultaneous','OrbitUniversal.all','OrbitUniversal.excludes',
    'OrbitJoint.all_labels','OrbitUniformField.joint','OrbitCapacity.packing',
    'OrbitGuard.raw','OrbitGuard.sufficient','OrbitGuard.crosses',
    'OrbitContext.Block.realize','OrbitContext.from_circuits','OrbitJob.digit',
    'OrbitJob.jobs','OrbitJob.geometry','OrbitGrid.optimal',
    'OrbitOptimal.uniform','OrbitFits.eventually_fits','OrbitPrices.prices',
    'OrbitPrices.ceiling_eq','OrbitUnitHigh.extend','OrbitReadout.fixed',
    'OrbitCatalyst.fixed','OrbitResidueBox.count']]
removed = {
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.jobThm',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch.exists_geometry',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.exists_grid',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_fits',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.law',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.exists_box',
    'FieldTarget.CylinderComparison.no_excess',
    'FieldTarget.OrbitCeiling.prices',
    'FieldTarget.OrbitDigit.digit',
    'FieldTarget.OrbitOptimal.digit',
    'FieldTarget.OrbitContext.supply',
    'FieldTarget.CylinderFloor.floor_rate',
    'FieldTarget.OrbitCap.raw',
    'FieldTarget.OrbitPositiveCap.exact_range',
}
guard_required = field_required[1:] + [
    'FieldTarget.PrimePairs.GuardedCylinder.matrices',
    'FieldTarget.PrimePairs.GuardedCylinder.rational',
    'FieldTarget.PrimePairs.GuardedCylinder.lift_layer',
    'FieldTarget.PrimePairs.GuardedCylinder.lower',
    'FieldTarget.PrimePairs.GuardedCylinder.checks',
    'FieldTarget.PrimePairs.GuardedCylinder.upper',
    'FieldTarget.PrimePairs.GuardedCylinder.strip',
    'FieldTarget.PrimePairs.GuardedCylinder.conclusion',
    'FieldTarget.PrimePairs.CylinderCertified.of_checks',
    'FieldTarget.PrimePairs.AnySelector.signal_on_powers',
    'FieldTarget.PrimePairs.AnySelector.forced',
    'FieldTarget.PrimePairs.AnySelector.lift_of_exact',
    'FieldTarget.PrimePairs.CylinderERH.reverse',
    'FieldTarget.PrimePairs.CylinderDet.exact_scale_pass',
    'FieldTarget.PrimePairs.SpireReader.matrix_decoded',
    'FieldTarget.OrbitGuard.cylinder',
    'FieldTarget.OrbitGuard.all_matrices',
    'FieldTarget.OrbitGuard.matrix',
    'CylinderBand.Twelve.row_dot',
    'SuperZeta.Moments.observations_exist',
    'FieldTarget.PrimePairs.AnySelector.common_signal',
    'FieldTarget.OrbitTogether.synchronized',
    'FieldTarget.OrbitFieldPowers.frequent',
    'FieldTarget.OrbitAny.rounded',
    'FieldTarget.OrbitGauss.all']
guard_forbid = {
    'FieldTarget.OrbitResidues.vanishing',
    'FieldTarget.OrbitResidues.embedded',
    'FieldTarget.OrbitResidues.supplied_erh',
    'FieldTarget.OrbitResidues.right',
    'FieldTarget.OrbitResidues.strip',
    'FieldTarget.PrimePairs.AnySelector.rational',
    'FieldTarget.PrimePairs.AnySelector.lift_layer',
    'FieldTarget.PrimePairs.AnySelector.lower',
    'FieldTarget.PrimePairs.AnySelector.checks',
    'FieldTarget.PrimePairs.AnySelector.upper',
    'FieldTarget.PrimePairs.AnySelector.strip'}
# Each key fixes a root, a positive control, a required set and a receipt prefix.
focus_required = [
    'FieldTarget.PrimePairs.FocusedCylinder.rational',
    'FieldTarget.PrimePairs.FocusedCylinder.lift_layer',
    'FieldTarget.PrimePairs.FocusedCylinder.lower',
    'FieldTarget.PrimePairs.FocusedCylinder.checks',
    'FieldTarget.PrimePairs.FocusedCylinder.upper',
    'FieldTarget.PrimePairs.FocusedCylinder.strip',
    'FieldTarget.PrimePairs.FocusedCylinder.conclusion',
    'FieldTarget.PrimePairs.CylinderCertified.of_checks',
    'FieldTarget.PrimePairs.AnySelector.signal_on_powers',
    'FieldTarget.PrimePairs.AnySelector.forced',
    'FieldTarget.PrimePairs.CylinderERH.reverse',
    'FieldTarget.PrimePairs.CylinderDet.exact_scale_pass',
    'FieldTarget.PrimePairs.SpireReader.matrix_decoded',
    'FieldTarget.OrbitGuard.matrix',
    'CylinderBand.Twelve.row_dot',
    'SuperZeta.Moments.observations_exist',
    'FieldTarget.PrimePairs.AnySelector.common_signal',
    'FieldTarget.OrbitTogether.synchronized',
    'FieldTarget.OrbitFieldPowers.frequent',
    'FieldTarget.OrbitAny.rounded',
    'FieldTarget.OrbitGauss.all',
    'FieldTarget.OrbitGuard.crosses',
    'FieldTarget.OrbitContext.Block.realize',
    'FieldTarget.OrbitContext.from_circuits',
    'FieldTarget.OrbitJob.digit',
    'FieldTarget.OrbitJob.jobs',
    'FieldTarget.OrbitJob.geometry',
    'FieldTarget.OrbitGrid.optimal',
    'FieldTarget.OrbitOptimal.uniform',
    'FieldTarget.OrbitFits.eventually_fits',
    'FieldTarget.OrbitPrices.ceiling_eq',
    'FieldTarget.OrbitUnitHigh.extend',
    'FieldTarget.OrbitReadout.fixed',
    'FieldTarget.OrbitCatalyst.fixed',
    'FieldTarget.OrbitResidueBox.count',
    'FieldTarget.PrimePairs.FocusedCylinder.boundary',
    'FieldTarget.PrimePairs.FocusedCylinder.lift_of_exact',
    'FieldTarget.OrbitFocused.input',
    'FieldTarget.OrbitFocused.from_inputs',
    'FieldTarget.OrbitFocused.raw',
    'FieldTarget.OrbitFocused.matrices',
    'FieldTarget.OrbitFocused.cylinder',
    'FieldTarget.OrbitAnalyticTurn.turn',
    'FieldTarget.OrbitAnalyticTurn.layer',
    'FieldTarget.OrbitReciprocity.of_l_theory',
    'FieldTarget.OrbitReciprocity.of_reciprocity',
    'FieldTarget.OrbitReciprocity.analytic',
    'FieldTarget.OrbitIntegerPrice.restrict_iff',
    'FieldTarget.OrbitIntegerPrice.of_upper',
    'FieldTarget.OrbitIntegerPrice.at_embedding',
    'FieldTarget.OrbitIntegerPrice.local_product',
    'FieldTarget.OrbitIntegerPrice.thermalize',
    'FieldTarget.OrbitPrices.bounded',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.hecke_hasResidues',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.heightObstruction']
focus_forbid = {
    'FieldTarget.PrimePairs.GuardedCylinder.supplied_erh',
    'FieldTarget.PrimePairs.PaintedTower.analytic',
    'FieldTarget.PrimePairs.AnySelector.lift_of_exact',
    'FieldTarget.OrbitGuard.cylinder',
    'FieldTarget.OrbitGuard.sufficient',
    'FieldTarget.OrbitPrices.prices',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Price.localProductFormula',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory',
    'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.frobAnalytic',
    'OAI.NumberTheory.Transcendence.Arith.CFT.Full',
    'OAI.NumberTheory.Transcendence.Arith.CFT.Full.assemblyStep'}
variants = {
    'focused': ('focusj','FocusedCylinder','FieldTarget.PrimePairs.FocusedCylinder.supplied_erh',
                'FieldTarget.OrbitAnalyticTurn.turn',focus_required,'focused'),
    'dependencies': ('anyj',root,target,'FieldTarget.OrbitGauss.all',required,''),
    'field': ('uniformj','OrbitResidues','FieldTarget.OrbitResidues.supplied_erh',
              'FieldTarget.OrbitJoint.all_labels',field_required,'uniform'),
    'guarded': ('guardj','GuardedCylinder','FieldTarget.PrimePairs.GuardedCylinder.supplied_erh',
                'FieldTarget.OrbitGuard.cylinder',guard_required,'guarded'),
}
recipe_hash = '2e3cebe4c49b1144c68ff8b2e63c780690ebb875a32a810f6f8820246dff9758'
valid = re.compile(r'[\w]+(?:\.[\w]+)*')
digest = re.compile('[a-f0-9]{64}')
allowed = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.M)


def read(p):
    return p.read_text(encoding='utf8')


def record(name):
    return json.loads(read(evidence / (name + '.json')))


def sha(s):
    return hashlib.sha256(s.encode('utf8')).hexdigest()


def matches(body, expected):
    return expected in {sha(body),sha(body.replace('\n','\r\n'))}


def path_for(folder, name, ext='.lean'):
    assert valid.fullmatch(name), name
    return folder.joinpath(*name.split('.')).with_suffix(ext)


def imports(s):
    return sorted(set(re.findall(r'(?m)^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',s)))


def positive(text):
    assert text.count('J_large : 100000 ≤ J') == 1
    return ('/- Positive-scale adaptation of OpenAI math (' + commit + '), Apache-2.0. -/\n'
            + text.replace('J_large : 100000 ≤ J','J_large : 1 ≤ J')
            .replace('is large ('+chr(96)+'≥100000'+chr(96)+'), fixed.', 'is a fixed positive integer in this variant.'))


def report(n, source, log):
    assert not re.search(r'error:|warning:|sorryAx|Lean.ofReduceBool',log), n
    names = re.findall(r'^#print axioms (\S+)',source,re.M)
    entries = allowed.findall(log)
    assert len(entries) == len(names) > 0,n
    for (full, axioms), short in zip(entries,names,strict=True):
        assert full == short or full.endswith('.'+short), (full,short)
        assert {x.strip() for x in axioms.split(',') if x.strip()} <= standard, full
    return names


def inputs(manifest, upstream=None, recipe=None):
    assert manifest['roots'] == [root,'OrbitResidues','GuardedCylinder','OrbitTuned','FocusedCylinder']
    assert manifest['root'] == root and manifest['target'] == target and manifest['scale'] == scale
    assert manifest['upstreamCommit'] == commit and manifest['portRecipe'] == recipe_hash
    assert 'version 4.35.0,' in manifest['version'] and lean_commit in manifest['version']
    if upstream:
        patch = read(recipe)
        assert matches(patch,recipe_hash), 'Incorrect port recipe'
        port = json.loads(patch)
    modules = manifest['modules']
    bodies, graph, affected = {}, {}, set()
    external = set()
    for n,r in modules.items():
        assert valid.fullmatch(n) and digest.fullmatch(r['sha256']), n
        assert r['imports'] == sorted(set(r['imports'])) and all(valid.fullmatch(x) for x in r['imports'])
        graph[n] = set(r['imports']) & modules.keys()
        external.update(set(r['imports']) - modules.keys())
        override = r.get('overlay',False)
        if override:
            affected.add(n)
        path = 'source/'+n.split('.')[-1]+'.lean' if override else '../source/'+n+'.lean'
        if n.startswith('OAI.'):
            assert override == (n == scale) and digest.fullmatch(r['upstream'])
            if not upstream:
                if not override:
                    continue
            else:
                source = read(path_for(upstream,n))
                assert sha(source) == r['upstream'], ('original',n)
                if n in port:
                    p = port[n]
                    assert sha(source) == p['before'],n
                    for start,end,text in reversed(p['edits']):
                        assert 0 <= start <= end <= len(source)
                        source = source[:start]+text+source[end:]
                    assert sha(source) == p['after'],('port',n)
                if override:
                    assert sha(source) == r['replaces'] and positive(source) == read(base/path),n
        elif override and 'replaces' in r:
            assert sha(read(base.parent/'source'/(n+'.lean'))) == r['replaces'], n
        if not n.startswith('OAI.') or override:
            assert r['source'] == path,n
            source = read(base/path)
        assert sha(source) == r['sha256'] and imports(source) == r['imports'], n
        bodies[n] = source
    assert {x.name for x in (base/'source').glob('*.lean')} == {n.split('.')[-1]+'.lean' for n in affected}
    assert 'J_large : 1 ≤ J' in bodies[scale] and '100000 ≤ J' not in bodies[scale]
    assert not any(n.endswith(('.Primes.Theorem','.ExtendedRiemannHypothesis.Main')) for n in modules)
    assert {n for n in external if n.split('.')[0] not in {'Lean','Mathlib','Batteries'}} == set(manifest['suppliers'])
    for n,meta in manifest['suppliers'].items():
        path = meta['path']
        assert digest.fullmatch(meta['object']) and path.endswith('.lean'),n
        assert not path.startswith('/') and '..' not in path.split('/') and re.fullmatch(r'[\w./-]+',path),n
    seen = set()
    stack = list(manifest['roots'])
    while stack:
        n = stack.pop()
        if n in seen:
            continue
        seen.add(n)
        stack.extend(graph[n])
    assert seen == set(modules), 'unexpected unreachable source'
    order = list(TopologicalSorter(graph).static_order())
    for n in order:
        if graph[n] & affected:
            affected.add(n)
    return bodies,order,affected


def check_build(manifest, bodies, affected):
    compilation = record('build')
    modules, objects = manifest['modules'],compilation['objects']
    assert set(objects) == set(modules) and all(digest.fullmatch(h) for h in objects.values())
    local = compilation['local']
    vendor = compilation['external']
    assert set(vendor) == {n for n in affected if n.startswith('OAI.')}
    assert set(local) == affected - set(vendor)
    total = 0
    for n in sorted(affected):
        v = modules[n]
        r = (vendor if n in vendor else local)[n]
        sig = r['sig']
        assert r['exit'] == 0 and sig['source'] == v['sha256'],n
        assert digest.fullmatch(sig['original']),n
        raw = sig['original'] if n in vendor else r['normalizedOriginal']
        assert raw == v.get('replaces',v['sha256']),n
        if n in vendor:
            assert r['objects'][n.split('.')[-1]+'.olean'] == objects[n]
            assert sig['imports'] == {d:vendor[d]['objects'] for d in v['imports'] if d in vendor},n
        else:
            assert r['object'] == objects[n]
            assert sig['imports'] == {d:objects[d] for d in v['imports'] if d in modules},n
            assert matches(r['output'],r['log']) and sha(r['output']) == r['normalizedLog'],n
            assert report(n,bodies[n],r['output']) == r['declarations'],n
            total += len(r['declarations'])
    assert compilation['checks'] == total
    print('Verified positive-scale build records',len(vendor),'upstream,',len(local),'project,',total,'axiom reports')
    return objects

path_checks = [('guarded','ValuePaths.lean','values',9),
               ('focused','FocusedPaths.lean','focused-values',13)]


def check_trace(manifest, objects):
    for key,(_,module,expected,witness,needs,kind) in variants.items():
        check_root(manifest,objects,key,module,expected,witness,needs,kind)
    modules = record('modules')
    assert set(modules) == {'OrbitAt52','OrbitGuard','OrbitResidues','OrbitAllPowers','OrbitPositiveCap',
                           'AnySelector',root,'GuardedCylinder','OrbitTuned',
                           'OrbitReciprocity','OrbitAnalyticTurn','OrbitFocused','FocusedCylinder'}
    for n,r in modules.items():
        assert r['module'] == n and r['exit'] == 0 and r['object'] == objects[n],n
        assert digest.fullmatch(r['driver']) and r['output'].strip() == 'KERNEL_REPLAY '+n,n

    for key,filename,receipt,count in path_checks:
        values = record(receipt)
        assert values['exit'] == 0 and values['object'] == objects[variants[key][1]]
        driver = read(base/filename)
        assert sha(driver) == values['driver']
        paths = [re.findall(r'`([\w.]+)',block) for block in driver.split('  checkPath [')[1:]]
        assert len(paths) == count and all(len(p)>1 and p[0] == variants[key][2] for p in paths)
        assert values['output'].splitlines() == ['VALUE_PATH '+' -> '.join(p) for p in paths]


def check_root(manifest,objects,key,module,expected,witness,needs,kind):
    trace = record(key)
    t, = trace['targets']
    assert trace['compiler'] == manifest['version'] and trace['status'] == t['status'] == 'PASS'
    assert t['target'] == expected and t['declarationCount'] == t['dependencyCount']+1 and not t['violations']
    assert set(t['collectAxioms']) == set(t['tracedAxioms']) == standard
    assert trace['modules'][module][module+'.olean'] == objects[module]
    audit = base.parent/'audit'
    driver = read(audit/'Trace.lean')
    assert sha(read(audit/'dependencies.py')) == trace['scriptSha256']
    assert trace['templateSha256'] in {sha(driver),sha(driver.removesuffix('\n')+'\r\n')}
    assert sha('import '+module+'\n'+driver) == trace['driverSha256']
    for name,d in t['watched'].items():
        if d['used']:
            assert d['path'][0] == expected and d['path'][-1] == name and len(d['path'])>1
    control = trace['positiveControl']
    assert control['detected'] and control['extraForbidden'] == witness
    assert control['hits'] and control['hits'][0]['path'] == t['watched'][control['extraForbidden']]['path']
    assert {'sorryAx','Lean.ofReduceBool','Lean.ofReduceNat',
            'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget',
            'OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.selects',
            'FieldTarget.PrimePairs.CylinderOrbit.supplied_erh'} <= set(trace['denyNames'])
    assert all(not t['watched'][n]['used'] for n in trace['denyNames'])
    for name in needs:
        assert t['watched'][name]['used'],name
    if kind:
        assert removed | {target,'FieldTarget.PrimePairs.AnySelector.conclusion'} <= set(trace['denyNames'])
    if kind == 'focused':
        assert focus_forbid <= set(trace['denyNames'])
    if kind in {'guarded','focused'}:
        assert guard_forbid <= set(trace['denyNames'])
    stem = kind+'-replay' if kind else 'replay'
    meta = record(stem)
    assert meta['status'] == 'PASS' and meta['exitCode'] == 0 and meta['version'] == manifest['version']
    assert (meta['target'],meta['module']) == (expected,module) and meta['inputs']['root'] == trace['modules']
    assert (meta['closureCount'],meta['moduleCount']) == (t['declarationCount'],t['moduleCount'])
    for key,filename in [('script','fresh_replay.py'),('driver','Fresh.lean'),('helper','dependencies.py')]:
        assert sha(read(audit/filename)) == meta['normalizedInputs'][key]
    log = read(evidence/(stem+'.log'))
    assert matches(log,meta['log']) and sha(log) == meta['normalizedLogSha256']
    assert set(meta['axioms']) == set(re.findall(r'^AXIOM (.*)$',log,re.M)) == standard
    assert log.startswith("CLOSURE "+str(meta['closureCount'])+" ") and " TRUST 0\nREPLAY_DONE\n" in log
    assert meta['rootCheck'] == log.splitlines()[-1] == (
        f"FINAL {meta['finalCount']} ROOT {expected} TYPE ExtendedRiemannHypothesis.Statement BODY_EQUAL")
    assert meta['finalCount'] >= meta['closureCount']
    assert all(digest.fullmatch(meta[k]) for k in ['objectInventorySha256','unabridgedSha256','closureSha256'])
    if kind:
        counts = record(kind+'-counts')
        p,u = counts['positive'],counts[kind]
        assert p == record('counts')['positive']
        assert (u['sha256'],u['target'],u['rows'],u['modules']) == (
            meta['closureSha256'],meta['target'],meta['closureCount'],meta['moduleCount'])
        assert sum(u['namespaces'].values()) == u['external']
        delta = counts['fromPositive']
        gone,new = [set(map(tuple,delta[k])) for k in ['dropped','added']]
        assert delta['shared']+len(gone) == p['external'] and len(gone) == len(delta['dropped'])
        assert delta['shared']+len(new) == u['external'] and len(new) == len(delta['added'])
        assert not gone & new
        assert {n for n,_ in gone} >= {n for n in removed if n.startswith('OAI.')}
    else:
        counts = record('counts')
        p = counts['positive']
        assert (p['sha256'],p['target'],p['rows'],p['modules']) == (
            meta['closureSha256'],meta['target'],meta['closureCount'],meta['moduleCount'])
        assert sum(p['namespaces'].values()) == p['external']
        for old,key in [('squares','fromSquares'),('standalone','fromStandalone')]:
            delta = counts[key]
            assert delta['shared']+len(delta['dropped']) == counts[old]['external']
            assert delta['shared']+len(delta['added']) == p['external']
            assert not set(map(tuple,delta['added'])) & set(map(tuple,delta['dropped']))
    print('Verified stored trust-zero replay',module,meta['closureCount'],'declarations,',
          meta['moduleCount'],'modules, BODY_EQUAL')


def prepare(path, bodies, order):
    path.mkdir(parents=True,exist_ok=False)
    for n in order:
        p = path_for(path/'src',n)
        p.parent.mkdir(exist_ok=True,parents=True)
        p.write_text(bodies[n],encoding='utf8',newline='\n')
    print('Prepared',len(order),'verified Lean sources in',path/'src',flush=True)


def rebuild(path, bodies, order, exe, fresh):
    prefix = Path(subprocess.check_output([exe,'--print-prefix'],text=True).strip()).resolve()
    exe = str(prefix/'bin'/('lean.exe' if os.name == 'nt' else 'lean'))
    version = subprocess.check_output([exe,'--version'],text=True)
    assert 'version 4.35.0,' in version and lean_commit in version,version
    out = path/'lib'
    out.mkdir()
    src = path/'src'
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(out),*(str(Path(p).resolve())
        for p in env.get('LEAN_PATH','').split(os.pathsep) if p),str(prefix/'lib/lean')])
    suppliers = record('sources')['suppliers']
    preflight = src/'CheckPositiveSuppliers.lean'
    preflight.write_text(''.join('import '+n+'\n' for n in sorted(suppliers)),encoding='utf8')
    subprocess.run([exe,'-j1','--tstack=65536',preflight.name],cwd=src,env=env,check=True)
    print('Loaded',len(suppliers),'additional direct suppliers',flush=True)
    for i,n in enumerate(order,1):
        p = path_for(src,n)
        dest = path_for(out,n,'.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        flags = ['-j2','--tstack=65536','-DautoImplicit=false']
        if not n.startswith('OAI.'):
            flags.extend(['-DwarningAsError=true','-DmaxHeartbeats=4000000'])
        assert read(p) == bodies[n]
        cmd = [exe,*flags,'-o',str(dest),str(p.relative_to(src))]
        run = subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log = run.stdout.decode('utf8',errors='replace')
        if run.returncode:
            print(log,flush=True)
            run.check_returncode()
        assert 'sorry' not in log,n
        if not n.startswith('OAI.'):
            report(n,bodies[n],log)
        if i%20 == 0 or n == root:
            print(i,len(order),n,flush=True)
    if fresh:
        for _,filename,receipt,_ in path_checks:
            values = subprocess.run([exe,'-j1','--tstack=65536','-DwarningAsError=true',
                                     '-DautoImplicit=false',filename],cwd=base,env=env,
                                    check=True,capture_output=True,text=True,encoding='utf8')
            assert values.stdout.splitlines() == record(receipt)['output'].splitlines()
        folder = path/'audit'
        folder.mkdir()
        for tool in ['dependencies.py','Trace.lean','Fresh.lean','fresh_replay.py','fresh_modules.py']:
            shutil.copyfile(base.parent/'audit'/tool,folder/tool)
        # A file avoids the command-line length limit on Windows.
        wrapper = ('import json,sys,dependencies as d\n'
                   'cfg=json.load(open("config.json",encoding="utf8"))\n'
                   'd.FORBIDDEN.update(cfg["forbid"])\n'
                   'd.WATCH.update(cfg["watch"])\n'
                   'sys.exit(d.main())\n')
        (folder/'run_trace.py').write_text(wrapper,encoding='utf8')
        for key,(label,module,name,control,needs,kind) in variants.items():
            trace = record(key)
            cfg = dict(forbid=trace['denyNames'],watch=sorted(trace['targets'][0]['watched']))
            (folder/'config.json').write_text(json.dumps(cfg),encoding='utf8')
            args = ['--label',label,'--lean',exe,'--lean-path',env['LEAN_PATH']]
            audit_args = [*args,'--module',module,'--target',name]
            for job,opts in [('run_trace.py',[*audit_args,'--positive-control',control]),
                             ('fresh_replay.py',audit_args),('fresh_modules.py',args)]:
                subprocess.run([sys.executable,'-B','-X','utf8',job,*opts],cwd=folder,env=env,check=True)
            result = json.loads(read(folder/(label+'.json')))
            t, = result['targets']
            assert result['status'] == 'PASS' and t['target'] == name and result['positiveControl']['detected']
            for n in needs:
                assert t['watched'][n]['used'],n
            fresh = folder/('fresh_'+label)
            receipt = json.loads(read(fresh/'fresh_receipt.json'))
            assert receipt['status'] == 'PASS' and set(receipt['axioms']) == standard
            assert receipt['rootCheck'] == (f"FINAL {receipt['finalCount']} ROOT {name} "
                                            "TYPE ExtendedRiemannHypothesis.Statement BODY_EQUAL")
            assert (t['declarationCount'],t['moduleCount']) == (receipt['closureCount'],receipt['moduleCount'])
            print('Fresh replay saved in',fresh)


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--upstream',type=Path,help='Pinned original lean/ root containing OAI/')
    p.add_argument('--port-recipe',type=Path,default=base.parents[2]/'public-comparison/port435.json')
    p.add_argument('--prepare',type=Path,help='Write to a new directory')
    p.add_argument('--build',action='store_true',help='Compile all prepared sources using LEAN_PATH suppliers')
    p.add_argument('--fresh',action='store_true',help='Run dependency trace and fresh kernel replay after --build')
    p.add_argument('--lean',default='lean')
    a = p.parse_args()
    if a.prepare and not a.upstream or a.build and not a.prepare or a.fresh and not a.build:
        p.error('--fresh needs --build, --build needs --prepare DIR, --prepare needs --upstream DIR')
    manifest = record('sources')
    bodies,order,affected = inputs(manifest,a.upstream,a.port_recipe)
    objects = check_build(manifest,bodies,affected)
    check_trace(manifest,objects)
    if a.upstream:
        print('Pinned source tree and overlays verified',len(bodies))
    if a.prepare:
        path = a.prepare.resolve()
        prepare(path,bodies,order)
        if a.build:
            rebuild(path,bodies,order,shutil.which(a.lean) or a.lean,a.fresh)


if __name__ == '__main__':
    main()
