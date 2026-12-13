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
def audit():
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
            shutil.copytree(tmp,export,dirs_exist_ok=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Python assertions must be enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--mathlib',action='store_true')
    mode.add_argument('--linked',action='store_true')
    options=parser.parse_args()
    order,subset=audit()
    if options.mathlib or options.linked:replay(subset if options.mathlib else order)
