"""Replay one theorem and its kernel dependencies in a trust-zero empty environment."""
import argparse, json, os, subprocess, sys, time
from pathlib import Path
sys.dont_write_bytecode = True
import dependencies as deps

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--module', default='DerivedComparisonERH')
    p.add_argument('--target', default='FieldTarget.PrimePairs.DerivedComparisonERH.supplied_erh')
    p.add_argument('--label', default='assembly')
    p.add_argument('--lean')
    p.add_argument('--lean-path')
    a = p.parse_args()
    if not all(deps.VALID.fullmatch(x) for x in [a.module,a.target,a.label]):
        p.error('invalid identifier')
    lean, roots = deps.paths(a)
    folder = deps.BASE / ('fresh_' + a.label)
    folder.mkdir(exist_ok=True)
    driver = deps.BASE / 'Fresh.lean'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)), LEAN_NUM_THREADS='1')
    cmd = [lean,'-j1','--tstack=65536','-DwarningAsError=true','--run',str(driver),a.module,a.target]
    log = folder/'fresh_run.log'
    report = folder/'fresh_receipt.json'
    manifest = folder/'fresh_closure.ndjson'
    def inputs():
        return dict(driver=deps.digest(driver), script=deps.digest(Path(__file__)),
                    helper=deps.digest(deps.BASE/'dependencies.py'),
                    compilerExe=deps.digest(Path(lean)),
                    root=deps.module_hashes([a.module],roots))
    info = dict(status='INCOMPLETE', command=cmd, LEAN_NUM_THREADS=1, inputs=inputs(),
                version=subprocess.check_output([lean,'--version'],text=True).strip())
    deps.write(report,info)
    start=time.monotonic()
    with log.open('wb') as out:
        result=subprocess.run(cmd,env=env,cwd=folder,stdout=out,stderr=subprocess.STDOUT)
    lines=log.read_text(encoding='utf8').splitlines()
    print(*lines[-12:],sep='\n',flush=True)
    info.update(exitCode=result.returncode,elapsedSeconds=time.monotonic()-start,log=deps.digest(log))
    if result.returncode:
        info['status']='FAILED'
        deps.write(report,info)
        return 1
    if inputs()!=info['inputs']:
        raise ValueError('inputs changed during replay')
    axs={s[6:] for s in lines if s.startswith('AXIOM ')}
    if not axs <= deps.STANDARD or not lines[-1].startswith('FINAL ') or (
        ' ROOT '+a.target+' TYPE ') not in lines[-1] or not lines[-1].endswith(' BODY_EQUAL'):
        raise ValueError('post-check missing or invalid')
    modules=set()
    with manifest.open(encoding='utf8') as f:
        for i,row in enumerate(f,1):
            n,m=json.loads(row)
            if i==1 and (n,m)!=(a.target,a.module):
                raise ValueError('root mismatch')
            modules.add(m)
    if i!=int(next(s.split()[1] for s in lines if s.startswith('CLOSURE '))):
        raise ValueError('manifest count mismatch')
    info.update(status='PASS',axioms=sorted(axs),closureCount=i,moduleCount=len(modules),
                finalCount=int(lines[-1].split()[1]),closureSha256=deps.digest(manifest),
                rootCheck=lines[-1])
    deps.write(report,info)
    return 0

if __name__=='__main__':
    sys.exit(main())
