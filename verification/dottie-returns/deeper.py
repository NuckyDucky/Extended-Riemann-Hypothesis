from longarc import extra
import os,time,sys,math
from pathlib import Path
import numpy as np
from concurrent.futures import ProcessPoolExecutor
def batch(items):
    rows=[]
    for i,j,x,y,s in items:
        n,bits=extra(x,y,s,24576)
        if n:rows.append((i,j,s,n,bits))
    return rows
def stack(path):return np.vstack([np.load(x) for x in sorted(Path(path).glob('[0-9]*.npy'))])
def run():
    out=Path('deep');out.mkdir(exist_ok=True)
    f=np.load(sys.argv[1]);c=f['code'];xs=f['x'];ys=f['y'];a=f['arc_plus'];b=f['arc_minus']
    r=stack('runs');e=stack('extra')
    ids=[]
    for s,v in ((1,a),(-1,b)):
        mask=np.isin(c,[-1,-4,-7]) & (v<=0)
        for table in (r,e):
            pick=table[table[:,2]==s]
            mask[pick[:,0],pick[:,1]]=False
        i,j=np.where(mask)
        ids.extend(zip(i.tolist(),j.tolist(),[s]*len(i)))
    np.random.default_rng(78).shuffle(ids)
    t=time.monotonic();total=len(ids);hits=0
    print(f'0/{total} | 0s | ETA ~3-5 min',flush=True)
    with ProcessPoolExecutor(max_workers=8) as p:
        for k in range(0,total,12000):
            dest=out/f'{k}.npy'
            sub=ids[k:k+12000]
            if not dest.exists():
                work=[(i,j,float(xs[j]),float(ys[i]),s) for i,j,s in sub]
                found=[r for g in p.map(batch,[work[q:q+32] for q in range(0,len(work),32)]) for r in g]
                np.save(out/'pending.npy',np.asarray(found,dtype=np.int32).reshape(-1,5))
                os.replace(out/'pending.npy',dest)
            hits+=len(np.load(dest));done=k+len(sub);elapsed=time.monotonic()-t
            print(f'{done}/{total} | {hits} extra arcs | elapsed {elapsed:.1f}s | ETA ~{elapsed*(total-done)/done:.0f}s',flush=True)
if __name__=='__main__':run()
