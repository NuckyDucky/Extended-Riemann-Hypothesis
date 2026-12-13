"""Audit the comparison sources and stored reports.
--mathlib compiles the dependency-closed Mathlib subset and replays each module.
--linked builds all modules using the additional project roots on LEAN_PATH.
"""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

base = Path(__file__).resolve().parent
root = base.parents[2]
allow = {'propext','Classical.choice','Quot.sound'}
allowed = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.M)
source = json.loads((base/'evidence/modules.json').read_text(encoding='utf8'))
records = source['modules']

def read(path):
    return path.read_text(encoding='utf8')
def sha(body):
    return hashlib.sha256(body).hexdigest()
def assertions(n,log):
    assert not re.search(r'error:|warning:|sorryAx|Lean.ofReduceBool',log),n
    src=read(base/records[n]['path'])
    names=re.findall(r'^\s*#print axioms (\S+)',src,re.M)
    rows=allowed.findall(log)
    assert len(rows)==len(names)==records[n]['checks']>0,n
    for (name,axioms),q in zip(rows,names,strict=True):
        assert name==q or name.endswith('.'+q),(name,q)
        assert {x.strip() for x in axioms.split(',') if x.strip()}<=allow,(name,axioms)
def check_fresh(stem, module, target):
    meta=json.loads(read(base/f'evidence/{stem}.json'))
    log=read(base/f'evidence/{stem}.log')
    assert meta['status']=='PASS' and meta['exitCode']==0
    assert meta['version']==source['compiler']
    assert meta['target']==target and meta['module']==module
    assert meta['inputs']['root'][module][module+'.olean']==records[module]['oleanSha256']
    for key,filename in [('script','fresh_replay.py'),('driver','Fresh.lean'),('helper','dependencies.py')]:
        data=read(base/'audit'/filename)
        assert meta['normalizedInputs'][key]==sha(data.encode())
    assert sha(log.encode())==meta['normalizedLogSha256']
    assert meta['log'] in {sha(log.encode()),sha(log.replace('\n','\r\n').encode())}
    assert set(meta['axioms'])==set(re.findall(r'^AXIOM (.*)$', log, re.M))<=allow
    assert log.startswith(f"CLOSURE {meta['closureCount']} ")
    assert " TRUST 0\nREPLAY_DONE\n" in log and meta['rootCheck']==log.splitlines()[-1]
    assert meta['rootCheck'].startswith(f"FINAL {meta['finalCount']} ROOT {target} TYPE ")
    assert meta['rootCheck'].endswith(' BODY_EQUAL')
    assert all(re.fullmatch('[a-f0-9]{64}',meta[k]) for k in
        ['objectInventorySha256','unabridgedSha256','closureSha256'])
    print('Verified stored trust-zero record',module,meta['closureCount'],'declarations')
def check_trace(stem, required=(), excluded=()):
    meta=json.loads(read(base/f'evidence/{stem}.json'))
    assert meta['compiler']==source['compiler'] and meta['status']=='PASS',stem
    assert meta['modules'] and meta['targets'],stem
    for key,filename in [('scriptSha256','dependencies.py'),('templateSha256','Trace.lean')]:
        data=read(base/'audit'/filename)
        # Original Trace.lean used CRLF only on its final line.
        final_crlf=data.removesuffix('\n')+'\r\n'
        assert meta[key] in {sha(data.encode()),sha(final_crlf.encode())},stem
    driver=''.join(f'import {m}\n' for m in meta['modules'])+read(base/'audit/Trace.lean')
    assert sha(driver.encode())==meta['driverSha256'],stem
    for n,files in meta['modules'].items():
        assert records[n]['oleanSha256']==files[n+'.olean'],n
    control=meta['positiveControl']
    assert control['detected'] and control['hits'],stem
    targets={t['target']:t for t in meta['targets']}
    for hit in control['hits']:
        path=hit['path']
        assert path[0] in targets and path[-1]==control['extraForbidden']==hit['name'],stem
        assert len(path)>1 and targets[path[0]]['watched'][path[-1]]['path']==path,stem
    for name,t in targets.items():
        assert t['status']=='PASS' and not t['violations'],name
        assert t['declarationCount']==t['dependencyCount']+1>1 and t['moduleCount']>0,name
        assert set(t['collectAxioms'])==set(t['tracedAxioms'])<=allow,name
        assert re.fullmatch('[a-f0-9]{64}',t['closureSha256']),name
        for k,v in t['watched'].items():
            if v['used']:
                assert v['path'][0]==name and v['path'][-1]==k and len(v['path'])>1,(name,k)
        for k in required:
            assert t['watched'][k]['used'],(name,k)
        for k in set(meta['denyNames'])|set(excluded):
            assert k in meta['denyNames'] and not t['watched'][k]['used'],(name,k)
    return meta

def check_erh_replay(stem, module, trace):
    target='FieldTarget.PrimePairs.'+module+'.supplied_erh'
    check_fresh(stem, module, target)
    rec=json.loads(read(base/f'evidence/{stem}.json'))
    t,=trace['targets']
    assert t['target']==target and rec['inputs']['root']==trace['modules']
    assert rec['closureCount']==t['declarationCount'] and rec['moduleCount']==t['moduleCount']
    assert rec['finalCount']>=rec['closureCount'] and set(rec['axioms'])==set(t['tracedAxioms'])==allow
    assert rec['rootCheck']==f"FINAL {rec['finalCount']} ROOT {target} TYPE ExtendedRiemannHypothesis.Statement BODY_EQUAL"
    return rec

def check_cylinder():
    import orientation_example
    orientation_example.self_test()
    for stem in ('assembly','derived','equivalence','radical','relative_checks','relative_local',
                 'two_moments','two_grid','relative_embedding','determinant_layer','spire'):
        check_trace(stem)
    ns='FieldTarget.PrimePairs.'
    oai='OAI.NumberTheory.ExtendedRiemannHypothesis.'
    keep=['CylinderBand.Twelve.row_dot','PrimeHorn.readStep_on_path',
          'SuperZeta.Moments.shuffled_limit','FieldTarget.CylinderFloor.floor_rate',
          'FieldTarget.CylinderCeiling.prices','FieldTarget.MinimalCompositum.upperEmbedding',
          ns+'RelativeSelector.disk_excess',ns+'TurnReading.exact_cost',
          ns+'TurnReading.twoTable_iff',ns+'CylinderDet.det_oriented',
          ns+'SpireReader.matrix_decoded',ns+'CylinderERH.estimate']
    exclude=[oai+'arithmeticBound',oai+'gainLowerBound',oai+'Primes.primeTarget',
             'OAI.NumberTheory.ERH.extended_riemann_hypothesis',
             'Dirichlet435.LFunction_eq_zero_re',ns+'RelativeERH.supplied_erh',
             ns+'DerivedComparisonERH.supplied_erh',ns+'SpireReader.supplied_erh']
    c=check_trace('connected',keep,exclude)
    assert [t['target'] for t in c['targets']]==[ns+'CylinderERH.supplied_erh']
    d=check_trace('direct',keep+[ns+'CylinderDirect.forced',ns+'CylinderDirect.boundary',
                  ns+'CylinderDirect.lift_of_exact',ns+'RelativeSelector.relative_excess',
                  ns+'CylinderERH.reverse','FieldTarget.DeterminantBudget.rank_pow_dvd',
                  'FieldTarget.FixedDottieMesh.covers','FieldTarget.CylinderComparison.no_excess'],
                  exclude+[ns+'CylinderERH.supplied_erh',ns+'CylinderERH.upper',
                           'FieldTarget.mixedThetaContinuation_ne_zero_above_seven_eighths',
                           'DedekindZetaZeroFree.dedekindZeta_ne_zero',
                           'FieldTarget.NinthPass.supplied_erh_iff_all_field_rh'])
    assert [t['target'] for t in d['targets']]==[ns+'CylinderDirect.supplied_erh']
    rec=check_erh_replay('fresh-direct','CylinderDirect',d)
    diff=json.loads(read(base/'evidence/exclusions.json'))
    assert diff['traceSha256']==[c['unabridgedSha256'],d['unabridgedSha256']]
    old,new=c['targets'][0],d['targets'][0]
    assert diff['closureSha256']==[old['closureSha256'],rec['closureSha256']]
    counts=diff['counts']
    assert counts['modules']==[old['moduleCount'],new['moduleCount']]
    assert counts['declarations']==[old['declarationCount'],new['declarationCount']]
    delta=diff['differences']
    assert [delta['common']+delta[k] for k in ('removed','added')]==counts['declarations']
    assert delta['removed']-delta['added']==counts['netReduction']
    for module,t in zip(diff['order'],[old,new]):
        assert diff['source']['roots'][module]['objectSha256']==records[module]['oleanSha256']
        for path in diff['selectedPaths'][module]:
            assert t['watched'][path[-1]]['path']==path
    assert diff['additionalForbiddenNames']==sorted(set(d['denyNames'])-set(c['denyNames']))
    o=delta['OAI']
    assert o['removed']==o['added']==0 and o['sameDeclarationPairs'] is True
    assert o['setSha256'][0]==o['setSha256'][1] and counts['OAI']['sameDeclarationPairs'] is True
    cert=check_trace('certified',keep+[ns+'CylinderDirect.boundary',ns+'CylinderDirect.lift_of_exact',
                   ns+'RelativeGrid.records',ns+'CylinderCertified.checks_of_one',
                   ns+'CylinderCertified.of_checks','FieldTarget.FixedDottieMesh.checked_grid_sound',
                   'FieldTarget.FixedDottieMesh.zero_free_rectangle',ns+'RelativeSelector.relative_excess'],
                   list(d['denyNames'])+[ns+'CylinderDirect.supplied_erh',ns+'CylinderDirect.upper',
                   ns+'CylinderDirect.strip',ns+'CylinderDirect.upper_of_bound'])
    assert [t['target'] for t in cert['targets']]==[ns+'CylinderCertified.supplied_erh']
    par=check_trace('parity',keep+['FieldTarget.CylinderDyadic.'+k for k in
          ('imbalance','dyadic_identity','sensor_pos','real_nonzero')]+[
          ns+'CylinderParity.rational',ns+'CylinderParity.upper',ns+'RelativeSelector.signal',
          ns+'CylinderDirect.boundary',ns+'CylinderDirect.lift_of_exact',ns+'RelativeGrid.records',
          ns+'CylinderCertified.checks_of_one',ns+'CylinderCertified.of_checks',
          'FieldTarget.FixedDottieMesh.checked_grid_sound','FieldTarget.FixedDottieMesh.zero_free_rectangle'],
          list(cert['denyNames'])+[oai+'riemannZeta_real_ne_zero',ns+'RelativeERH.rational',
          ns+'RelativeSelector.rational_excess',ns+'CylinderDirect.lower',ns+'CylinderCertified.upper',
          ns+'CylinderCertified.supplied_erh','FieldTarget.CylinderComparison.all_late'])
    assert [t['target'] for t in par['targets']]==[ns+'CylinderParity.supplied_erh']
    check_erh_replay('fresh-parity','CylinderParity',par)
    sq=check_trace('squares',[x for x in keep if x != ns+'RelativeSelector.disk_excess']+[
          'FieldTarget.SquareMesh.no_collision','FieldTarget.SquareMesh.make',
          'FieldTarget.SquareRound.rounded','FieldTarget.CylinderDyadic.real_nonzero',
          ns+'CylinderSquares.square_signal',ns+'CylinderSquares.square_relative_excess',
          ns+'CylinderSquares.upper_of_one',ns+'CylinderSquares.lift_of_exact',ns+'CylinderERH.reverse',
          ns+'CylinderDirect.boundary',oai+'Primes.Round.Mesh.sample',oai+'Primes.Round.choose_options'],
          list(par['denyNames'])+[oai+'Primes.round_statement',oai+'Primes.Round.exists_dispersing_mesh',
          ns+'CylinderParity.supplied_erh',ns+'RelativeSelector.signal',ns+'RelativeSelector.relative_excess'])
    assert [t['target'] for t in sq['targets']]==[ns+'CylinderSquares.supplied_erh']
    assert sq['positiveControl']['extraForbidden']=='FieldTarget.SquareMesh.no_collision'
    check_erh_replay('fresh-squares','CylinderSquares',sq)
    orbit_required = [x for x in keep if x != ns+'RelativeSelector.disk_excess']+[
          'FieldTarget.CylinderDyadic.real_nonzero',ns+'CylinderERH.reverse',ns+'CylinderDirect.boundary',
          ns+'RelativeSelector.layer_disk_detects',ns+'CylinderCertified.of_checks',
          'FieldTarget.FixedDottieMesh.checked_grid_sound','FieldTarget.ShiftRank.events',
          'FieldTarget.OrbitChoice.product_test','FieldTarget.OrbitChoice.partition',
          'FieldTarget.OrbitChoice.moments','FieldTarget.OrbitEnergy.budget',
          'FieldTarget.OrbitWeights.tail','FieldTarget.GlobalSquareMesh.make',
          'FieldTarget.SquareSeparation.separated','FieldTarget.OrbitSample.simultaneous',
          'FieldTarget.OrbitSample.all_shifts','FieldTarget.OrbitExposure.bound',
          'FieldTarget.OrbitBands.pair','FieldTarget.OrbitTransfer.exact_sum',
          'FieldTarget.OrbitRates.of_size','FieldTarget.OrbitRound.uniform',
          'FieldTarget.OrbitRound.rounded', ns+'OrbitSelector.powers', ns+'OrbitSelector.checks',
          ns+'OrbitSelector.lift_of_exact',ns+'OrbitSelector.conclusion',oai+'Primes.Round.Mesh.score']
    orbit_excluded = list(sq['denyNames'])+[
          oai+'Primes.Round.Mesh.sample',oai+'Primes.Round.choose_options',
          oai+'Primes.Round.eventually_fits',oai+'Primes.Round.Mesh.realize',
          oai+'Primes.Round.sum_ite_le_unique',ns+'CylinderSquares.supplied_erh',
          'FieldTarget.SquareRound.rounded','FieldTarget.SquareMesh.make',ns+'RelativeSelector.disk_excess']
    orbit=check_trace('orbit',orbit_required,orbit_excluded)
    assert [t['target'] for t in orbit['targets']]==[ns+'CylinderOrbit.supplied_erh']
    assert orbit['positiveControl']['extraForbidden']=='FieldTarget.OrbitChoice.product_test'
    print('Verified stored comparison traces and the signed matrix example')

def audit():
    check_cylinder()
    check_fresh('fresh','DerivedComparisonERH','FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh')
    check_fresh('fresh-half','OddHoffman','SuperZeta.OddScale.half_spectrum')
    check_fresh('fresh-dottie','OddDottieProduct','SuperZeta.RelativeSeries.dottie_product')
    check_fresh('fresh-roots','OddRootRecovery','SuperZeta.RelativeSeries.root_recovery')
    check_fresh('fresh-scale','OddScaleFree','SuperZeta.RelativeSeries.scale_free_recovery')
    check_fresh('fresh-trace','OddTraceExact','SuperZeta.Moments.trace_interval_120')
    check_fresh('fresh-cosine','OddDottieCheck','SuperZeta.UnitSpectrum.dottie_interval_120')
    check_fresh('fresh-shuffle','OddShuffledLimit','SuperZeta.Moments.shuffled_limit')
    report=read(base/'evidence/lean-reports.txt')
    assert report.splitlines()[0]==source['compiler']
    found={p.stem for d in ('source',) for p in (base/d).glob('*.lean')}
    assert found==records.keys()
    deps={}
    for n,r in records.items():
        assert re.fullmatch(r'[A-Za-z]\w*',n) and r['path']==f'source/{n}.lean'
        src=read(base/r['path'])
        assert sha(src.encode())==r['sha256'],n
        deps[n]=set(re.findall(r'^(?:public\s+)?import\s+(?:all\s+)?(\S+)',src,re.M))
        assert report.count(f'\n[{n}]\n')==1,n
        block=report.split(f'\n[{n}]\n')[1].split('\n[')[0].strip()
        assert block.endswith('KERNEL_REPLAY '+n),n
        assertions(n,block)
    assert sum(r['checks'] for r in records.values())==source['checks']
    order=list(TopologicalSorter({k:v & deps.keys() for k,v in deps.items()}).static_order())
    subset=[]
    for n in order:
        if all(p.startswith('Mathlib') or p in subset for p in deps[n]):
            subset.append(n)
    print('Local record and normalized source check passed',len(order),'modules',source['checks'],'reports')
    print('Mathlib-only subset',len(subset),'modules')
    return order,subset
def replay(order, export=None):
    exe=Path(subprocess.check_output(['lean','--print-prefix']).decode().strip())/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    version=subprocess.check_output([exe,'--version']).decode().strip()
    assert '4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version,version
    checker=root/'verification/stable-prime-horn-all-ranks/ReplayOne.lean'
    assert checker.is_file(),checker
    paths=[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as directory:
        tmp=Path(directory)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(tmp),*paths]))
        for n in order:
            p=base/records[n]['path']
            target=tmp/(n+'.olean')
            env.update(ERH_BATCH_MODULE=n,ERH_BATCH_OLEAN=str(target))
            result=subprocess.run([exe,'-j2','-M11000','--tstack=65536','-DwarningAsError=true',
                '-DautoImplicit=false','-DmaxHeartbeats=4000000','-o',target,p.name],
                env=env,cwd=p.parent,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=result.stdout.decode('utf8',errors='replace')
            if result.returncode:print(log,flush=True)
            result.check_returncode()
            assertions(n,log)
            run=subprocess.run([exe,'-j1','-M11000','--tstack=65536',checker],env=env,cwd=p.parent,
                                check=True,stdout=subprocess.PIPE)
            assert run.stdout.decode().strip()=='KERNEL_REPLAY '+n,n
            print('KERNEL_REPLAY',n,flush=True)
        if export is not None:
            import shutil
            shutil.copytree(tmp,export)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--mathlib',action='store_true')
    mode.add_argument('--linked',action='store_true')
    parser.add_argument('--save-objects',type=Path,metavar='DIR',
                        help='Preserve successful module builds for independent replay in a new directory')
    options=parser.parse_args()
    if options.save_objects is not None:
        if not (options.mathlib or options.linked):
            parser.error('--save-objects needs --linked or --mathlib')
        if options.save_objects.exists():
            parser.error('--save-objects must name a new directory')
    subprocess.run([sys.executable,'-B','-X','utf8',str(base/'positive/verify.py')],check=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(base/'axis/verify.py')],check=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(base/'axis/collision/check.py')],check=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(base/'axis/collision/radix/verify_radix.py')],check=True)
    order,subset=audit()
    if options.mathlib or options.linked:replay(subset if options.mathlib else order,options.save_objects)
