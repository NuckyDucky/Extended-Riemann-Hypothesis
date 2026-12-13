"""Snapshot hashes for each reachable module object, using the replay search path."""
import argparse, json, sys
from pathlib import Path
sys.dont_write_bytecode = True
import dependencies as deps

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--label',default='assembly')
    p.add_argument('--lean')
    p.add_argument('--lean-path')
    a=p.parse_args()
    if not deps.VALID.fullmatch(a.label):
        p.error('invalid label')
    lean,roots=deps.paths(a)
    folder=deps.BASE/('fresh_'+a.label)
    names=folder/'fresh_closure.ndjson'
    before=deps.digest(names)
    lines=(folder/'fresh_run.log').read_text(encoding='utf8').splitlines()
    count=int(next(line for line in lines if line.startswith('CLOSURE ')).split()[1])
    mods=set()
    with names.open(encoding='utf8') as f:
        for i,row in enumerate(f,1):
            mods.add(json.loads(row)[1])
    if i!=count:
        raise ValueError('manifest not complete')
    # Narrow candidate roots by the first path segment without changing their order.
    prefixes={m.split('.')[0] for m in mods if '.' in m}
    possible={key:[r for r in roots if (r/key).is_dir()] for key in prefixes}
    hashes={}
    for i,m in enumerate(sorted(mods),1):
        hashes.update(deps.module_hashes([m],possible[m.split('.')[0]] if '.' in m else roots))
        if i%500==0: print(i,len(mods),flush=True)
    if before!=deps.digest(names):raise ValueError('manifest changed')
    result=dict(scope='Reachable module files on disk at snapshot time, including available private and server parts.',
                closureSha256=before,moduleCount=len(mods),modules=hashes)
    dest=folder/'fresh_modules.json'
    deps.write(dest,result)
    print(dest.name,len(mods),deps.digest(dest),flush=True)

if __name__=='__main__':
    main()
