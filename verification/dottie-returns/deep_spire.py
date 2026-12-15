"""Run or resume the CPU depth pass on a saved 4K GPU render, outside the public site."""
from pathlib import Path
import argparse, hashlib, subprocess, sys, time
import numpy as np
from interval_replay import xs,ys

def main():
    p=argparse.ArgumentParser()
    p.add_argument('grid',type=Path)
    p.add_argument('--workers',type=int,default=6,help='Processes for the final interval replay')
    args=p.parse_args()
    grid=args.grid.resolve()
    with np.load(grid) as src:
        if not np.array_equal(src['x'],xs) or not np.array_equal(src['y'],ys):
            p.error('expected the 4097 by 3512 Dottie atlas')
    if not (grid.parent/'period.png').is_file():p.error('missing period.png next to the grid')
    home=Path(__file__).resolve().parent
    digest=hashlib.sha256(grid.read_bytes())
    for script in ('collect','slowclock','longarc','deeper','interval_replay'):
        digest.update((home/(script+'.py')).read_bytes())
    out=grid.parent/'depth'/digest.hexdigest()[:20]
    out.mkdir(exist_ok=True,parents=True)
    stages=[('collect',grid,'runs'),('longarc',grid,'extra'),('deeper',grid),
            ('depth_tables',grid,out),('depth_replay','--directory',out,'--workers',str(args.workers)),
            ('depth_render',grid,'--directory',out,'--preview',out/'fan.png')]
    start=time.monotonic()
    print('Output',out,flush=True)
    for i,(script,*params) in enumerate(stages,1):
        print(f'{i}/{len(stages)} | {script} | elapsed {time.monotonic()-start:.0f}s | '
              'stage ETA follows after first batch',flush=True)
        subprocess.run([sys.executable,'-B',str(home/(script+'.py')),*map(str,params)],cwd=out,check=True)
    print(f'Done in {time.monotonic()-start:.0f}s. See {out}',flush=True)

if __name__=='__main__':main()
